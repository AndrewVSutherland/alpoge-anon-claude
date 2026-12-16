module
public import P.Framework.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
public import P.Framework.DyadicCycleBound.SparseCompaction.IsAlgebraicIntermediateField
import P.Framework.DyadicCycleBound.MatchingTransfer.SlotsIdle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma submoduleMembership_15 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma boxLePow [Val] {T : ℕ} {ι : Type} [Fintype ι] {frameInProof : Frame} {h i : ℕ} {p q : AddBoxData} {f : (zMod T → ι → F) → submoduleInProof_3}
    (H : Box frameInProof h i p f) (e : p.epImpl = q.epImpl) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, StarCastGtCondition.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma sumLeCard_25 {ValuationSubringValuationCondition : Type} [Fintype ValuationSubringValuationCondition] {b : ValuationSubringValuationCondition → ℝ} {act fl : ValuationSubringValuationCondition → ℕ} {S : ℝ} {N w x σ PrimrecPredEncCondition Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * PrimrecPredEncCondition ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ PrimrecPredEncCondition) (hCardBound_14 : card ValuationSubringValuationCondition * N ≤ PrimrecPredEncCondition) (hΔ : Δ ≤ PrimrecPredEncCondition * w)
    (hν : ν ≤ PrimrecPredEncCondition * w) : ∑ t, b t ≤ 2 * (card ValuationSubringValuationCondition * S - Δ - ν) := by
  have hBijectiveGtAct : (64 * PrimrecPredEncCondition : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have hLogIdentity_126 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ PrimrecPredEncCondition := by exact_mod_cast hσ
  have hCardIdentity_112 : (card ValuationSubringValuationCondition * N : ℝ) ≤ PrimrecPredEncCondition := by exact_mod_cast hCardBound_14
  have hValueNeZero_15 : (Δ : ℝ) ≤ PrimrecPredEncCondition * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ PrimrecPredEncCondition * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card ValuationSubringValuationCondition * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left hBijectiveGtAct hw, mul_le_mul_of_nonneg_left hLogIdentity_126 (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right hCardIdentity_112 hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def submoduleMembership_2 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def elimInl_13 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma elimEqSubmoduleMembership (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (elimInl_13 e q v)) = submoduleMembership_2 (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

lemma sumIdentity_365 {A : Type} [Fintype Q] [Fintype A] (f : (zMod T × Q → A → F) → submoduleInProof_3) :
    ∑ u : zMod T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def Bd {ValuationSubringValuationCondition A dualNumber : Type} [Fintype ValuationSubringValuationCondition] [Fintype dualNumber] (fl : Bool × Bool → dualNumber → A) (σ : ℕ) (y : ValuationSubringValuationCondition → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma inrGt_13 [Val] [Fintype Q] {dualNumber : Type} [Fintype dualNumber] {s : ℕ} {IsOpenIsConnectedCondition : ((X ⊕ A₁) ⊕ A₂ → F) → submoduleInProof_3} (h : submoduleInProof_14 s IsOpenIsConnectedCondition)
    (e : Q → X → Y) (fl : Bool × Bool → dualNumber → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × dualNumber) ≤ 2 ^ T) :
    ArgCondition (4 * (10 ^ 5 * (card (Q × dualNumber) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : zMod T → Y ⊕ Q × (A₁ ⊕ A₂) → F => adjoinEqTop (Bd fl σ fun (t : zMod T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : zMod T × Q, IsOpenIsConnectedCondition fun v => x t.1 (elimInl_13 e t.2 v) := by
  have hb : StarCastGtCondition (card (Bool × Bool) * (10 ^ 5 * (card (Q × dualNumber) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : zMod T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, adjoinEqTop (∑ g, wt (fun k : Q × dualNumber => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    StarCastGtCondition.inlMemInr fun c => StarCastGtCondition.subringLinearMap (sumGt_7 (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : StarCastGtCondition (card Q * s) 0 fun (_ : Unit) (x : zMod T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, IsOpenIsConnectedCondition fun v => x g (elimInl_13 e q v) := StarCastGtCondition.detLog (submoduleGtProd fun q => submoduleGt_5 h (elimInl_13 e q))
  refine StarCastGtCondition.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [Bd, ← prodIdentity (K := submoduleInProof_3)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => propextExactsEq (K := submoduleInProof_3) ?_
    simp only [Fintype.sum_prod_type, submoduleMembership_15]
  · exact (Fintype.prod_prod_type fun t : zMod T × Q => IsOpenIsConnectedCondition fun v => x t.1 (elimInl_13 e t.2 v)).symm

lemma mulEqInl [Fintype Q] {J submoduleSubmonoidEnd Kv S : Type} (z : zMod T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) (a b : zMod T → Q × S → F) :
    submoduleInProof_87 z * adjoinEqTop (a = b) = ∏ t, PrImpl (fun j => isAlgebraicIntermediateField_3 (algebraicIndependentAlgebraic z a b) t (.inl j)) *
      adjoinEqTop (∀ j, isAlgebraicIntermediateField_3 (algebraicIndependentAlgebraic z a b) t (.inr (false, j)) = isAlgebraicIntermediateField_3 (algebraicIndependentAlgebraic z a b) t (.inr (true, j))) := by
  simp only [submoduleInProof_87, isAlgebraicIntermediateField_3, algebraicIndependentAlgebraic, supIdentity, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, prodIdentity]
  congr 1
  exact propextExactsEq ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma submoduleInProof_649 (P : Prop) {lo hi : ℕ} : CoeffSupportCondition lo hi (adjoinEqTop P : submoduleInProof_3) := by
  unfold adjoinEqTop; split_ifs
  · simpa using CoeffSupportCondition.natAbsMvPolynomial (lo := lo) (hi := hi) 1
  · exact CoeffSupportCondition.aevalIff

theorem existsCardValuationCondition [Val] {frameInProof : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : AddMonoidAlgebraData} {p' : AddBoxData}
    (HI : CardMatrixCondition frameInProof.D i p x w s C) (hF : frameInProof.Flat i (i + 3) h) (Q J submoduleSubmonoidEnd : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd]
    (hQ : card Q ≤ W) (hJImpl : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card submoduleSubmonoidEnd ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.SignIdentityWittVectorCondition h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : frameInProof.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (inrInProof_2 : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ ValuationCondition : (zMod T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → ValuationCondition S) ∧
        Box frameInProof h (i + 3) p' fun y : zMod T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          adjoinEqTop (ValuationCondition fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * submoduleInProof_87 y) :
    Box frameInProof h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := addSubgroupInProof x w)) := by
  obtain ⟨A₁, A₂, J', dualNumber, matrixInProof_2, _, _, _, _, _, F₁, IsOpenIsConnectedCondition, r, f₁, f₂, nm, hA, hJ', depInProof_134, hMatrixBound_9, hPCImpl, hLc, hr, E1Impl, E2, hnm, hCutEqMin⟩ :=
    HI J submoduleSubmonoidEnd N k τ hJImpl hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨ValuationCondition, filterInProof_55, hB⟩ := inrInProof_2 J' hJ'
  choose bbImpl hbbImpl hbb' using hCutEqMin
  have hCStrictBound_2 : card (zMod T) = 2 ^ T := by simp
  have isAdicCompleteIdeal_2 : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have algebraMapInProof : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card dualNumber ≤ W * (E * N) := Nat.mul_le_mul hQ (depInProof_134.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → dualNumber → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have subgroupInProof_24 := inrGt_13 (T := T) hPCImpl (supIdentity (Q := Q) (Λ := J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ addSubgroupInProof x w)) (S := J × addSubgroupInProof x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ kkImpl : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.CompCondition
      fun v : ((Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ addSubgroupInProof x w) ⊕ Bool × Q × J × addSubgroupInProof x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (elimInl_13 supIdentity kkImpl.1 u)) kkImpl.2 := fun kkImpl => by
    obtain ⟨i₀, φ, hφ⟩ := hr kkImpl.2
    exact ⟨elimInl_13 supIdentity kkImpl.1 i₀, φ, fun v => hφ _⟩
  have H := Box.primesENNRealLeX (f := submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := addSubgroupInProof x w)) (e := 3) (m := m) _ _ hr' subgroupInProof_24
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) hJImpl)
    refine boxLePow H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨HeightTransferImpl.mulBoundInProof_38.trans ((HeightTransferImpl.prodLeCard_2 fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (submoduleInProof_649 _).mul (CoeffSupportCondition.inlMemInr fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, hCStrictBound_2, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (algebraMapInProof.trans hm')
  · intro c hc
    have hc2Impl : c + card (zMod T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + frameInProof.s ≤ h := by
      have : card (zMod T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, hCStrictBound_2, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have hMulEqGcongr_5 : C * N * w ≤ E * N * w := by gcongr
    have R2Impl := frameInProof_57 (Z := zMod T → Q × (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ addSubgroupInProof x w)) → F) (AddSubgroupMatrixWIdentityData := zMod T → Q × (J × addSubgroupInProof x w) → F)
      (ValuationSubringValuationCondition := zMod T × Q) (m' := E * N * w) (σ := σ)
      (E1Impl.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.intermediateFieldGt le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) hc2Impl
      (leTransAddLeAddLeft hp (by rw [Fintype.card_prod, hCStrictBound_2]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => isAlgebraicIntermediateField_3 (algebraicIndependentAlgebraic q.1 q.2.1 q.2.2) t
    have hc3 : c + card (zMod T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (zMod T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, hCStrictBound_2, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → submoduleInProof_3, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let TwoFamGenSymData : (zMod T × Q → submoduleInProof_16 J submoduleSubmonoidEnd x w → F) → (zMod T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      ValuationCondition fun rr => r (submoduleMembership_2 (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : zMod T × Q → submoduleInProof_16 J submoduleSubmonoidEnd x w → F) (a : zMod T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (submoduleMembership_2 (z t) (a t)) = nm (submoduleMembership_2 (z' t) (a' t))) → (Bd fl σ a → Bd fl σ a') ∧ (TwoFamGenSymData z' a' → TwoFamGenSymData z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : zMod T × Q × J' => r (submoduleMembership_2 (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (submoduleMembership_2 (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show ValuationCondition _
      rw [e]
      exact hg
    refine SubmoduleSpanCondition_3.trans (k := 2) (k' := 1) (SubmoduleSpanCondition_3.congr R2Impl (fun z a b => ?_) (fun z a b => ?_))
      (SubmoduleSpanCondition_3.congr (frameGtSum (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.intermediateFieldGt (by omega) (by omega) le_rfl) (fun z a => IsOpenIsConnectedCondition (submoduleMembership_2 z a) * PrImpl (r (submoduleMembership_2 z a))) (fun z a => nm (submoduleMembership_2 z a)) bbImpl
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (submoduleInProof_649 _),
          by rw [mul_comm]; exact HeightTransferImpl.mulBoundInProof_38.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact hbbImpl ν c) (fun _ y => Bd fl σ y) TwoFamGenSymData hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact mulEqInl z a b
    · rw [elimGt_4]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine propextExactsEq (K := submoduleInProof_3) ?_
      simp only [Bd, FlatCondition, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a hbdImpl hg hG0Impl
      have hAddEqBy_103 : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := sumLeCard_25 (ValuationSubringValuationCondition := zMod T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (PrimrecPredEncCondition := 2 ^ T * W * N) (Δ := frameInProof.Δ) (ν := card (zMod T × Q) * card matrixInProof_2)
        (b := fun t => bbImpl (nm (submoduleMembership_2 (z t) (a t))) false + bbImpl (nm (submoduleMembership_2 (z t) (a t))) true)
        (act := fun t => wt fun j => r (submoduleMembership_2 (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (hG0Impl t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, hCStrictBound_2]
        push_cast
        ring
      · have := lt_of_not_ge (mt (filterInProof_55 _) hg)
        simp only [submoduleMembership_15] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := hbdImpl (false, false)
        have h2 := hbdImpl (false, true)
        have h3 := hbdImpl (true, false)
        have h4 := hbdImpl (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, hCStrictBound_2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, hCStrictBound_2, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (hMatrixBound_9.trans hAddEqBy_103)
    · rw [← sumIdentity_365]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, isAlgebraicIntermediateField_3 (algebraicIndependentAlgebraic z a b) t = fun v => algebraicIndependentAlgebraic z a b t.1 (supIdentity t.2 v) := fun _ => rfl
      simp only [elimEqSubmoduleMembership, submoduleInProof_87, hi, TwoFamGenSymData, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← mulIdentity_11]
      ring

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
