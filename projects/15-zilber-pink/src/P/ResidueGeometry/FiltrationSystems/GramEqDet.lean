module
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.ResidueGeometry.FiltrationSystems.SpanGtIndicatorIdentity
public import P.ResidueGeometry.FiltrationSystems.CommConstSmul
import P.ResidueGeometry.FiltrationSystems.PrimePowerFiltrationSystemLow
import P.ResidueGeometry.FiltrationSystems.CardBound

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}
namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D)

def gramEqDet (γ : ℝ → ℝ≥0) (n : ℕ) : Ultralimits.BotStepLinesCases W n := fun E a =>
  boxSum Finset.univ fun α => boxSum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → MixedSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem submoduleIdentity_36 (γ : ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = boxSum Finset.univ fun α => S.aevalNeIdeal γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem submoduleIdentityUnivUniqueGt (γ : ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.gramEqDet γ n (fun _ : Unit => E) a = S.aevalNeIdeal γ n (fun j => a ((), j)) E := by
  simp [submoduleIdentity_36, boxSum]

omit [W.IsDense] [DecidableEq σ] in
private theorem spanIdentityEq (γ : ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E (t • a) = t • S.gramEqDet γ n E a := by
  rw [submoduleIdentity_36, submoduleIdentity_36, spanIdentity_3]
  exact spanIdentity fun α _ => S.spanIdentityMulSmulEq γ t _ (E α)

private theorem addIdentity_7 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E (a + b) = S.gramEqDet γ n E a ⊞₂ S.gramEqDet γ n E b := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  rw [submoduleIdentity_36, submoduleIdentity_36, submoduleIdentity_36, ← flat.spanIdentity_5 (fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _))
    fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _)]
  exact spanIdentity fun α _ => S.addIdentity_119 hγ (valuationIdentity_2 α) _ _

theorem finsuppIdentity_3 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.gramEqDet γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (iffCardSubmoduleIndep.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  rw [submoduleIdentity_36,
    flat.spanIdentity_9 (Finset.mem_univ α) (mem α _ (S.coneInProof_12 hγ (u α) _)) fun β _ hβ => ?_,
    S.addIdentity_106 hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.valueEqZero_95 γ (E β)

private theorem matrixIdentity_95 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hE : IsUniformLocal fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : conePairing (S.gramEqDet γ n E a) (S.gramEqDet γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n (weightInner p γ γ') x y * b y := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, -, supportIdentity⟩ := S.matrixEqZero_5 hE
  rw [submoduleIdentity_36, submoduleIdentity_36, flat.matrixIdentity_76 (fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _))
    (fun α _ => mem α _ (S.coneInProof_12 hγ' (valuationIdentity_2 α) _))]
  simp only [Fintype.sum_prod_type, Ultralimits.cardEqT]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.matrixEqMin_9 hγ hγ' (valuationIdentity_2 α)]
    simp
  · rw [supportIdentity α β _ _ e (S.coneInProof_12 hγ (valuationIdentity_2 α) _) (S.coneInProof_12 hγ' (valuationIdentity_2 β) _)]
    simp [e]

private theorem matrixConditionGt_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    IsPolarToInvariants (S.gramEqDet γ n E a) ∧ IsFixedByStabilizer (fun ω α => E α ω) (S.gramEqDet γ n E a) := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.matrixEqZero_5 hE
  exact hN _ (flat.spanMembership fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _))

private theorem flatMemGt_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.gramEqDet γ n E a = S.gramEqDet γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  refine flat.spanIdentity_19 i (fun α => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _)) fun α hα => ?_
  exact (congrArg (S.aevalNeIdeal γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.valueEqZero_95 γ (E α))

private theorem spanIdentity_52 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.gramEqDet γ n E a =
      (S.aevalNeIdeal γ n (fun j => a (α, j)) (E α) ⊞₂ S.aevalNeIdeal γ n (fun j => a (β, j)) (E β)) ⊞₂
      boxSum ((Finset.univ.erase α).erase β) fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  exact flat.spanIdentity_6 e fun α => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _)

private theorem combIdentity_8 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, Ultralimits.subMembership (fun j => a (α, j)) m ≤ Ultralimits.subMembership (fun j => a (β, j)) m) :
    S.gramEqDet γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.gramEqDet γ n E a := by
  have two := IsDenseHjTheory.coordGt_2 hE e
  rw [S.spanIdentity_52 hγ (IsDenseHjTheory.updateGt_2 hE e u χ) e, S.spanIdentity_52 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.mulIdentity_272 hγ _ u (indepIff.1 (IsDenseHjTheory.addGt_4 two _)).1,
    S.submoduleInProof_261 hγ _ ha _ _ two]
  congr 1
  exact spanIdentity fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem spanGe_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, IsBoundedWeight p (δ α i)) ∧
      IsAsymptotic Ξ (S.gramEqDet γ n E a) (boxSum Finset.univ fun α => digitFiltration D n (δ α) (E α)) := by
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => IsDenseHjTheory.constMeasure, iffDistMeasureHy.2 ?_⟩
    rw [submoduleIdentity_36]
    refine spanIdentity fun α _ => ?_
    simp [aevalNeIdeal, digitFiltration]
  · have row : ∀ α, natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [natDegreeNeEval, Matrix.one_apply]
    have hSubmoduleZModEqZMod_4 : ∀ α i, submoduleZMod_14 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = digitAt p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.seven_le; omega)⟩
      have zero : digitAt p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [digitAt]
      have one : digitAt p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [digitAt, ZMod.val_one]
      funext ω
      simp [submoduleZMod_14, natDegreeNeEval, Matrix.one_apply, apply_ite (digitAt p 0), zero, one]
    choose δ coneAckMembershipNe isOpenMemTarget using fun α => S.matrixGe hγ (valuationIdentity_2 α) fun j => a (α, j)
    have h := chartImpl hE 1 isUnit_one δ coneAckMembershipNe (fun α => S.aevalNeIdeal γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.eqvSpanIdentity_2 hγ _).eqv.aevalEqU (valuationIdentity_2 α))
      (fun α => by rw [row]; exact isOpenMemTarget α) (by have := S.seven_le; omega)
    simp only [hSubmoduleZModEqZMod_4] at h
    exact ⟨_, δ, coneAckMembershipNe, h⟩

theorem spanGeDigits (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    SubMatrixLowRelEqCases (S.gramEqDet γ n E a) := by
  obtain ⟨Ξ, δ, hδ, isOpenMemTarget⟩ := S.spanGe_2 hγ hE a
  have digits := IsDenseHjTheory.zModGt hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) digits
  have sum : (boxSum Finset.univ fun α => digitFiltration D n (δ α) (E α)) =
      boxSum Finset.univ fun q : σ × Fin n => D.weightedFiltration (δ q.1 q.2) (digitAt p q.2 ∘ E q.1) := by
    rw [flat.spanIdentity_15 fun q => mem _ q (hδ _ _)]
    exact spanIdentity fun α _ => flat.spanIdentity_38 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at isOpenMemTarget
  rw [SubMatrixLowRelEqCases, isOpenMemTarget.castGtNeSec.1, isOpenMemTarget.castGtNeSec.2.1]
  exact spanGtIndicatorIdentity_2 D (by have := S.seven_le; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem lamInProof_3 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) :
    Ultralimits.SubmoduleZModSmulOnePointData (S.gramEqDet γ n) (weightInner p γ γ) (weightMass p γ) lam where
  add E a b hE := S.addIdentity_7 hγ hE a b
  smul E t a _ := S.spanIdentityEq γ E t a
  gram E a b hE := S.matrixIdentity_95 hγ hγ hE a b
  sub E i a hE ha := S.flatMemGt_2 hγ hE i ha
  zMod_5 E a g hE := by
    rw [submoduleIdentity_36, submoduleIdentity_36, spanIdentity_2]
    refine spanIdentity fun α _ => ?_
    exact (S.eqvSpanIdentity_2 hγ _).eqv g _ ((iffCardSubmoduleIndep.1 hE).1 α)
  mvPolynomialDvdAeval E a α β u χ e hu hE ha := S.combIdentity_8 hγ hE a e hu.unit χ ha
  submoduleZMod_22 E Z f a hE ind ha := by
    have eqv := (S.eqvSpanIdentity_2 hγ fun j => a ((), j)).eqv
    have bound := (S.lamGt_8 hγ le fun j => a ((), j)).existsAddOfLeAddIdentityGt eqv (mul_le_of_le_one_right' ha)
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    exact addIdentity_10 eqv bound hE ind f
  mod E E' a hE hEImpl := by
    have h := distLeAdd (S.eqvSpanIdentity_2 hγ fun j => a ((), j)).eqv
      (valuationIffComap.1 (S.lamGt_8 hγ le fun j => a ((), j))) hE hEImpl
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    simpa using h
  submoduleZMod_45 E Z a hE ind := by
    have hx := S.coneInProof_12 hγ hE fun j => a ((), j)
    have cone := (S.coneMatrixCondition hE).2
    have h := distIdentity_2 ind (cone _ hx).1 (matrixCondition hE.1) (cone _ (hx.box (S.coneInProof_10 E))).1
      (cone _ hx).2
      (submoduleMatrix_3 hE.1) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrix_3 ind.2.1)
    rw [Ultralimits.lab, one_smul, submoduleIdentityUnivUniqueGt, ← S.matrixIdentity_307 hγ hE]
    simp [← (entropyFiltration_pair_and_orthogonal_of_indep ind).1] at h
    exact h.2.1
  yMembership _ _ _ _ := GaussianGeometry.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨sumLeMul, fa⟩ := S.matrixConditionGt_2 hγ hE a
    obtain ⟨nb, fb⟩ := S.matrixConditionGt_2 hγ hE b
    have matrixMulVec := S.addIdentity_7 hγ hE a b ▸ (S.matrixConditionGt_2 hγ hE (a + b)).1
    exact (distIdentity_2 ind sumLeMul nb matrixMulVec fa fb hy.2 hy'.2).1
  mean E a hE := (S.matrixConditionGt_2 hγ hE a).1.eNNRealLeBall
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.spanGeDigits hγ hE a).spanGtIndicatorIdentity 2
    refine (Ultralimits.CombToNNRealTheory.distLeIntegral _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem xIdentity_46 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.gramEqDet γ n E a := by
  have zero : S.gramEqDet γ n E 0 = 0 := by simpa using S.spanIdentityEq γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.valueEqZero_21 hγ ((iffCardSubmoduleIndep.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.finsuppIdentity_3 hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.addIdentity_7 hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.spanIdentityEq γ E c a).symm⟩

omit [Fintype σ] in
private theorem mulBoundInProof_152 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    Ultralimits.cardEqT σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold Ultralimits.cardEqT
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem distLeSum (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.gramEqDet γ n E a) (S.gramEqDet γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * hasSumGtSum p γ γ' := by
  have hd : 0 ≤ hasSumGtSum p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, Ultralimits.cardEqT σ n (hasSumGtSum p γ γ') x y = Ultralimits.cardEqT σ n (weightInner p γ γ) x y +
      Ultralimits.cardEqT σ n (weightInner p γ' γ') x y - 2 * Ultralimits.cardEqT σ n (weightInner p γ γ') x y := by
    intro x y
    rw [measurePrimeIdentity_3 hγ.1 hγ'.1]
    unfold Ultralimits.cardEqT
    split_ifs <;> ring
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, S.matrixIdentity_95 hγ hγ hE, S.matrixIdentity_95 hγ' hγ' hE,
    S.matrixIdentity_95 hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mulBoundInProof_152 hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem combEqSpan {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, window η l ⊆ windowRange p) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : IsUniformLocal fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = boxSum Finset.univ fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.coneInProof_11 (filterIndicatorBase (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (valuationIdentity_2 q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      boxSum s fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.spanIdentityEq E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.addIdentity_7 E _ _ hE, 𝒥.spanIdentityEq E _ _ hE, one, ih,
        spanIdentity_4 flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem toNNRealIdentity_5 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, window η l ⊆ windowRange p) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Ultralimits.tendstoGtElimDistinct 𝒥 E a = S.gramEqDet (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) n E a := by
  obtain ⟨valuationIdentity_2, -⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (windowIndicator η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.coneInProof_11 (filterIndicatorBase (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • windowIndicator η l) n (j + 1) (E α) =
      boxSum Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (windowIndicator η l) n (j + 1) (E α) := by
    intro α j
    rw [S.sumEqSpan (fun l _ => (filterIndicatorBase (hΛ _ l.2)).smul _) j.2 (valuationIdentity_2 α)]
    exact spanIdentity fun l _ => S.powIdentity_10 (filterIndicatorBase (hΛ _ l.2)) _ j.2 (valuationIdentity_2 α)
  rw [← Finset.sum_coe_sort Λ, Ultralimits.tendstoGtElimDistinct, S.combEqSpan hΛ 𝒥 h hE, submoduleIdentity_36,
    flat.spanIdentity_15 fun q => m _ _ _ _]
  refine spanIdentity fun α _ => ?_
  rw [flat.spanIdentity_15 fun q => m _ _ _ _, aevalNeIdeal, flat.spanIdentity_33 fun l _ j _ => m _ _ _ _]
  refine spanIdentity fun j _ => ?_
  rw [steps, spanIdentity_3]
  exact spanIdentity fun l _ => mul_smul _ _ _

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
