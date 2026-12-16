module

public import P.Framework.TensorValuations.LabelledTensors.ProtectedPadicValRat
import P.Framework.TensorValuations.LabelledTensors.ZeroLocusNeEval

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (hG0Impl : 0 < G)
include hG0Impl

set_option linter.unusedSectionVars false

private theorem isBoundedAtImInftyGtModularForm (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = sInfLog F ℓ G (tensorPower n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (existsLtOfCsInfLtLogExp hG0Impl (valueNeZero_8 h0 n) hr).padicValRatLeR hG0Impl (x := fun v _ => x v)
    (by simpa [tensorPower] using pow_ne_zero n hx)
  simp [tensorPower, padicValRat.pow] at this
  linarith

private theorem subadditiveGt (h0 : S ≠ 0) : Subadditive fun n => sInfLog F ℓ G (tensorPower n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => existsLtOfCsInfLtLogExp hG0Impl (F := F) (ℓ := ℓ) (y := y) (valueNeZero_8 h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).kroneckerMapEqTrace hG0Impl (h n)).finrankBound_19 hG0Impl (singleEqMul S m n).1).rBound_13 hG0Impl (valueNeZero_8 h0 _)
  dsimp only
  linarith

private theorem tendstoGtAtTop_65 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => sInfLog F ℓ G (tensorPower n S) y / n) atTop (𝓝 (isAlgClosedIsLocalRing F ℓ G S y)) := by
  have hs := subadditiveGt hG0Impl (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := isBoundedAtImInftyGtModularForm hG0Impl (F := F) (ℓ := ℓ) (y := y) h0
  rw [show isAlgClosedIsLocalRing F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold isAlgClosedIsLocalRing; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem atTopInProof_18 (h0 : S ≠ 0) (h : isAlgClosedIsLocalRing F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a) := by
  filter_upwards [(tendstoGtAtTop_65 hG0Impl h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn hn0Impl
  rw [div_lt_iff₀ (by exact_mod_cast hn0Impl), mul_comm] at hn
  exact existsLtOfCsInfLtLogExp hG0Impl (valueNeZero_8 h0 n) hn

theorem mulPos (h0 : S ≠ 0) (h : isAlgClosedIsLocalRing F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a) :=
  ((eventually_gt_atTop 0).and (atTopInProof_18 hG0Impl h0 h)).exists

theorem ExpPolynomialCondition.mulLeR {n : ℕ} (h : ExpPolynomialCondition F ℓ G y (tensorPower n S) r) (h0 : S ≠ 0) :
    n * isAlgClosedIsLocalRing F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [tensorPower] using h.padicValRatLeR hG0Impl (x := fun _ i => i.elim0) (by simp [tensorPower])
  · have h1 : isAlgClosedIsLocalRing F ℓ G S y ≤ sInfLog F ℓ G (tensorPower n S) y / n := csInf_le (isBoundedAtImInftyGtModularForm hG0Impl h0) ⟨n, hn, rfl⟩
    have h2 := h.rBound_13 hG0Impl (valueNeZero_8 h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem ExpPolynomialCondition.mBound_2 {n : ℕ} (h : ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    isAlgClosedIsLocalRing F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mulLeR hG0Impl h0) (by exact_mod_cast hn)

private theorem valuationIdentity_23 (h : ∀ᶠ n : ℕ in atTop, ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => ExpPolynomialCondition.existsProtected (F := F) (ℓ := ℓ) (G := G) (y := y) (tensorPower n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono hG0Impl (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono hG0Impl (by linarith [le_max_right K 0])

private theorem integralGtSum {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), ExpPolynomialCondition F ℓ G y (tensorPower n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : ExpPolynomialCondition F ℓ G y (integralInProof fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := ExpPolynomialCondition.integralInProof hG0Impl fun i => h i (Fintype.card {k // u k = i})
  refine (hK.finrankBound_19 hG0Impl (MaxCondition.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono hG0Impl ?_
  · simp only [integralInProof, tensorPower]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem sumLeLog_2 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → isAlgClosedIsLocalRing F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, ExpPolynomialCondition F ℓ G y (tensorPower n (T i)) (n * (s + ε) + K) := fun i => by
    refine valuationIdentity_23 hG0Impl ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show tensorPower n (T i) = 0 from funext fun z => by simp [tensorPower, hi, hn.ne']]
      exact ExpPolynomialCondition.aevalIff _
    · exact atTopInProof_18 hG0Impl hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, ExpPolynomialCondition F ℓ G y (tensorPower n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show tensorPower n (∑ i, T i) = ∑ u : Fin n → ι, integralInProof fun k => T (u k) from
      funext fun z => by simp [tensorPower, integralInProof, Fintype.prod_sum]]
    refine ExpPolynomialCondition.mprInProof (fun u => integralGtSum hG0Impl hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ hG0Impl.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact ProdIteEqNatDegreeProdLeTheory.aLeB_2 (c := ∑ i, K i) fun n => by linarith [(hw n).mulLeR hG0Impl h0]

end ArithmeticProofFramework.FlatRealization
