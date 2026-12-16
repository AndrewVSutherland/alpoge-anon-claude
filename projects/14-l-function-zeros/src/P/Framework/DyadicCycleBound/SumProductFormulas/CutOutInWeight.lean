module

public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType
import P.Framework.DyadicCycleBound.SumProductFormulas.AddIdentity
import P.Framework.DyadicCycleBound.SumProductFormulas.Box

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical AbsProdMapDomainRingHomTheory
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def CutOutInWeightCondition {U : Type} [Fintype U] (σ : ℕ) (st : U → addMonoidAlgebra) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem hsplitMap {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : AddMonoidAlgebraData) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → addMonoidAlgebra → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (valuationWithZero_4 : ∀ y, AddMonoidAlgebraCondition_2 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = adjoinEqTop (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      AddMonoidAlgebraCondition_2 (-p.b) (g y u (some false)) ∧ AddMonoidAlgebraCondition_2 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.SignIdentityWittVectorCondition h (card U) σ) :
    CoreCondition (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, adjoinEqTop (I y u))
      (∑ y, ℓ y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → addMonoidAlgebra, adjoinEqTop (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → addMonoidAlgebra,
    adjoinEqTop (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (adjoinEqTop (I y u) : ℚ) =
      ∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (adjoinEqTop (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (addIdentity_249 (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (cardDivLeOne (g y) (fun u => by
        rw [(hg y u).1, indepInProof_5]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have hZImpl : AddMonoidAlgebraCondition_2 0 (∑ y, ℓ y * Z y) := by
    refine sumMembership_7 fun y _ => destZpowAdd (zpowAddTwoNeZero (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (valuationWithZero_4 y) (sumMembership_7 fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [oneIdentity_2 hs, one_mul]
        exact cardInProof_51 (g y) (fun u => by rw [(hg y u).1]; exact exactsInProof _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [valueEqZero_9 hs, zero_mul]; exact someInProof
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := hZImpl
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma prodLePow_5 {U : Type} [Fintype U] {m u σ : ℕ} (g : U → addMonoidAlgebra → submoduleInProof_3)
    (hg : ∀ v t, idealEqLog D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    idealEqLog D (∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → addMonoidAlgebra, ∏ v, idealEqLog D (g v (st v)) := (sumBound_2 _ _).trans (sum_le_sum
        fun st _ => mulLeCard.trans ((mul_le_of_le_one_left (valueNonneg _ _)
          (oneBound_3 _)).trans (prodBound _ _)))
    _ = ∏ v, ∑ t, idealEqLog D (g v t) := sumIdentity_8 fun v t => idealEqLog D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        valueNonneg _ _) fun v _ => by
        rw [sumEqAdd, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem sumCongrLeRflMap {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : AddMonoidAlgebraData} (L : Y → submoduleInProof_3)
    (I : Y → U → Prop)
    (g : Y → U → addMonoidAlgebra → submoduleInProof_3) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, CoeffSupportCondition 0 i (L y))
    (hn : ∑ y, idealEqLog D (L y) ≤ 2 ^ c) (hg : ∀ y u, ConstVarSaturationData D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.SignIdentityWittVectorCondition h u σ) :
    CoreCondition (2 / 2 ^ s) (comapBoundZeroLeOneLe H i (∑ y, L y * ∏ u, adjoinEqTop (I y u)))
      (comapBoundZeroLeOneLe H (i + 1) (∑ y, L y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u))) := by
  have hProdIdentity_18 : ∀ y, CoeffSupportCondition i (i + 1) (∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)) := fun y =>
    CoeffSupportCondition.mprInProof fun st _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun u _ => (hg y u).epImpl _)
  have hP : ∀ e k, RangeSubmoduleCondition H i (e + Finsupp.single i k) ↔ RangeSubmoduleCondition H i e := finsuppIff_2 le_rfl
  have evalEqCoeff : ∀ {ι : Type} (s : Finset ι) (f : ι → submoduleInProof_3), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => coeffSumIdentity s f
  have ex : ∀ b : Y → submoduleInProof_3, (∀ y, CoeffSupportCondition i (i + 1) (b y)) →
      comapBoundZeroLeOneLe H i (∑ y, L y * b y) = ∑ y, comapBoundZeroLeOneLe H i (L y) * ev (b y) := fun b hb => by
    simp only [comapBoundZeroLeOneLe, coeffSumIdentity]; exact sum_congr rfl fun y _ => coeffSumIdentity_3 hP (hb y)
  have hl : ∑ y, |comapBoundZeroLeOneLe H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => subPosCoeffSumLe hi (hL y)).trans hn
  have hexpImpl := hsplitMap (s := s) p (fun y => comapBoundZeroLeOneLe H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => destZpowAdd (coeffSumSubPos hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : idealEqLog D (∑ y, L y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, idealEqLog D (L y) * 2 ^ (u * (p.m + 2)) := (sumBound_2 _ _).trans (sum_le_sum
          fun y _ => mulLeCard.trans (mul_le_mul_of_nonneg_left
            (prodLePow_5 _ (fun v t => (hg y v).norm t) hU) (valueNonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (CoeffSupportCondition.mprInProof fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((hProdIdentity_18 y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => CoeffSupportCondition.inlMemInr fun u _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl]
  rw [ex _ hProdIdentity_18] at ht
  simp only [evalEqCoeff, searchProcedureMvPolynomial, someEq, coeffIdentity_16] at ht ⊢
  exact (hexpImpl.trans ht).mono (le_of_eq (by ring))

lemma ConstVarSaturationData.sumSmallGt (p : AddMonoidAlgebraData) : ConstVarSaturationData D i p True fun s => adjoinEqTop (s = none) :=
  ⟨fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl, by simp only [sumEqAdd, someEq]; simp,
    by rw [someEq]; simp, by rw [someEq]; simp [someInProof], by rw [someEq]; simp [someInProof],
    fun _ => (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩

lemma ConstVarSaturationData.mono {p p' : AddMonoidAlgebraData} {I : Prop} {g : addMonoidAlgebra → submoduleInProof_3} (h : ConstVarSaturationData D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : ConstVarSaturationData D i p' I g :=
  ⟨h.epImpl, h.sum, h.small.trans (by gcongr; norm_num), destZpowAdd h.pole (by omega),
    destZpowAdd h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem matrixLePow_11 {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : matrixInProof_7 → Prop)
    (T : X → Y → submoduleInProof_3)
    (hT : idealMvPowerSeries_6 n T) (he : ∀ x y, CoeffSupportCondition 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, lengthInProof e ≤ d) :
    ((Matrix.of fun x y => coeffSum P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast matrixLeCard_6 (i := i) P T A B hAB fun x y e heImpl =>
          ⟨fun j hj => (he x y e heImpl j hj).2, hd x y e heImpl⟩
    _ ≤ _ := by push_cast; gcongr

theorem cardLeRank_2 {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, CoreCondition (1 / (16 * card X)) (adjoinEqTop (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  cardLeRank A hA hc

namespace idealMvPowerSeries_6
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → submoduleInProof_3}
lemma mono (h : idealMvPowerSeries_6 n T) (e : n ≤ n') : idealMvPowerSeries_6 n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : idealMvPowerSeries_6 n T) (e : ∀ x y, T' x y = T x y) : idealMvPowerSeries_6 n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : idealMvPowerSeries_6 n T) (f : X' → X) (g : Y' → Y) : idealMvPowerSeries_6 n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : idealMvPowerSeries_6 n T) : idealMvPowerSeries_6 n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → submoduleInProof_3) : idealMvPowerSeries_6 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → submoduleInProof_3) : idealMvPowerSeries_6 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → submoduleInProof_3) : idealMvPowerSeries_6 (card X) T :=
  ⟨X, inferInstance, fun m x => adjoinEqTop (m = x), fun m y => T m y, le_rfl,
    fun x y => (sumIdentity_4 x fun m => T m y).symm⟩
lemma mul (h : idealMvPowerSeries_6 n T) (h' : idealMvPowerSeries_6 n' T') : idealMvPowerSeries_6 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', h1Impl, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 h1Impl (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma algebraMapIff [Fintype J] {T : J → X → Y → submoduleInProof_3} (h : ∀ j, idealMvPowerSeries_6 n (T j)) :
    idealMvPowerSeries_6 (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma mprInProof [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → submoduleInProof_3} (h : idealMvPowerSeries_6 n T) :
    idealMvPowerSeries_6 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end idealMvPowerSeries_6

open W (F)
def CutOutInWeightImpl {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → submoduleInProof_3) : Prop :=
  idealMvPowerSeries_6 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeightImpl
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → submoduleInProof_3}
lemma mono (h : CutOutInWeightImpl sd b T) (e : b ≤ b') : CutOutInWeightImpl sd b' T :=
  idealMvPowerSeries_6.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeightImpl sd b T) (e : ∀ x, T' x = T x) : CutOutInWeightImpl sd b T' :=
  idealMvPowerSeries_6.congr h fun _ _ => e _
lemma aevalIff : CutOutInWeightImpl sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma intermediateFieldGt {flagInProof_2 : Λ' → Bool} (h : CutOutInWeightImpl sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, flagInProof_2 j = sd i → x j = y j) → g x i = g y i) :
    CutOutInWeightImpl flagInProof_2 b fun x => T (g x) :=
  (idealMvPowerSeries_6.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma supportEqAlgebraMap {flagInProof_2 : Λ' → Bool} (h : CutOutInWeightImpl sd b T) (r : Λ → Λ') (e : ∀ i, flagInProof_2 (r i) = sd i) :
    CutOutInWeightImpl flagInProof_2 b fun x => T fun i => x (r i) :=
  h.intermediateFieldGt (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma detLog (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeightImpl sd 0 T := by
  unfold CutOutInWeightImpl; rw [Real.rpow_zero]
  cases p
  · exact (idealMvPowerSeries_6.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (idealMvPowerSeries_6.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : CutOutInWeightImpl sd b T) (h' : CutOutInWeightImpl sd b' T') : CutOutInWeightImpl sd (b + b') fun x => T x * T' x := by
  unfold CutOutInWeightImpl; rw [Real.rpow_add two_pos]; exact idealMvPowerSeries_6.mul h h'
lemma inlMemInr [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → submoduleInProof_3} (h : ∀ j, CutOutInWeightImpl sd (b j) (T j)) :
    CutOutInWeightImpl sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using detLog (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma mprInProof [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → submoduleInProof_3} (p : Λ' → Bool) (h : CutOutInWeightImpl (Sum.elim sd p) b T) :
    CutOutInWeightImpl sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (idealMvPowerSeries_6.mprInProof (idealMvPowerSeries_6.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma cutOutInWeightGt (i j : Λ) : CutOutInWeightImpl sd (if sd i = sd j then 0 else 1) fun x => adjoinEqTop (x i = x j) := by
  split_ifs with hs
  · exact detLog (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : idealMvPowerSeries_6 (2 ^ (1 : ℝ)) fun a b : F => (adjoinEqTop (a = b) : submoduleInProof_3) := (idealMvPowerSeries_6.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact propextExactsEq eq_comm
lemma algebraMapIff [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → submoduleInProof_3}
    (h : ∀ j, CutOutInWeightImpl sd b (T j)) : CutOutInWeightImpl sd (b + n) fun x => ∑ j, T j x := by
  unfold CutOutInWeightImpl at h ⊢
  refine (idealMvPowerSeries_6.algebraMapIff h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end CutOutInWeightImpl

end
end ArithmeticProofFramework.DyadicCycleBound
