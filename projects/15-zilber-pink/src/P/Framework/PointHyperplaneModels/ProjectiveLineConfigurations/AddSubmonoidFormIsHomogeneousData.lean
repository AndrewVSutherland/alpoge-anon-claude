module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapDomainEqDegree
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
namespace FinRotateCeilSubNatCastTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (c : TopIntSmulSubData M)

def subInProof_30 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure AddSubmonoidFormIsHomogeneousData (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (subInProof_30 c m).1
  fix : ∀ w, (fun _ => w) ∈ (subInProof_30 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem mulIdentity_393 (m : ℤ) (w : M.W) :
    (c.iccIff.choose m).1 ((c.iccIff.choose m).1 w) = (c.iccIff.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.1 m)) w

private theorem iccEqW_2 (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.iccIff.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.iccIff.choose_spec.2.2.1) w

private theorem aevalIffSumAlgEquiv {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.iccIff.choose l).1 ((c.iccIff.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.iccIff.choose_spec.2.1 l m h)) w

private theorem iccIffEqZero {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), SubmoduleSystem.Sub.subInProof_3 (c.iccIff.choose i) (⊤ : M.Sub Unit)).1) :
    (c.iccIff.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), SubmoduleSystem.Sub.subInProof_3 (c.iccIff.choose i) (⊤ : M.Sub Unit)) ≤
      SubmoduleSystem.Sub.subInProof_18 (c.iccIff.choose l) ⊥ := iSup₂_le fun i hi => (SubmoduleSystem.Sub.galoisConnectionSub _).le_iff_le.1 (by
    rw [← SubmoduleSystem.Sub.mulIdentity_15, c.iccIff.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), SubmoduleSystem.Sub.botIdentity])
  exact congrFun (SubmoduleSystem.Sub.subIff_3.1 (SubmoduleSystem.Sub.iffIffSub_2.1 (hle h))) ()

private theorem locIff (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.iccIff.choose l).1 w = 0 := by
  rw [c.iccIff.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => iccIffEqZero c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.iccIff.choose l).1 w by
    funext; simp [Finset.sum_apply, iccEqW_2]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => SubmoduleSystem.Sub.subInProof_3 (c.iccIff.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem stepIffIccIff (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.iccIff.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using locIff c (m + 1) w

private theorem iccIffEqZero_2 {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.iccIff.choose l).1 w = 0 :=
  iccIffEqZero c (P := fun i => i ≤ m) (not_le.2 hl) (c.iccIff.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem submoduleSystemIdentity_54 (m : ℤ) : subInProof_30 c m = SubmoduleSystem.Sub.subInProof_3 (c.iccIff.choose m) ⊤ :=
  (c.iccIff.choose_spec.2.2.2.1 m).symm

theorem tEqPolynomial (m : ℤ) : ∃ π, AddSubmonoidFormIsHomogeneousData c m π := by
  refine ⟨(c.iccIff.choose m).1, fun w => submoduleSystemIdentity_54 c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (stepIffIccIff c m _).2 fun l hl => ?_, fun w hw => (stepIffIccIff c m w).1 hw m le_rfl,
    fun S hS w hw => (c.iccIff.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, hvImpl⟩ := (submoduleSystemIdentity_54 c m ▸ hw : (fun _ => w) ∈ (SubmoduleSystem.Sub.subInProof_3 _ ⊤).1)
    rw [← congrFun hvImpl ()]
    exact mulIdentity_393 c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (locIff c m w).1 hw l hl, aevalIffSumAlgEquiv c hl.ne, sub_zero]
    · rw [map_sub, mulIdentity_393, sub_self]

theorem stepEqBot_17 (m : ℤ) : c.z.step (m + 1) ⊓ subInProof_30 c m = ⊥ := by
  refine eq_bot_iff.2 fun v hvImpl => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := hvImpl
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← iccEqW_2 c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((stepIffIccIff c m _).1 h₁ l) (iccIffEqZero_2 c h₂)

theorem botIdentity_32 {m : ℤ} (h : m < -c.R) : subInProof_30 c m = ⊥ := by
  have h0 : c.iccIff.choose m = 0 := by
    calc c.iccIff.choose m = c.iccIff.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.iccIff.choose l := by rw [c.iccIff.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.iccIff.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [submoduleSystemIdentity_54, h0, SubmoduleSystem.Sub.botIdentity]

theorem rangeBound_22 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ subInProof_30 c (c.R - i)) : ∑ i ∈ Finset.range N, rank (Y i) ≤ rank T := by
  have hlevel : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, rank ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, rank (Y i) := by
    intro n
    induction n with
    | zero => simp [FiniteMassSubmoduleSystem.rank_bot]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          hlevel n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (stepEqBot_17 c (c.R - n)).le
      have h := rank_sup_add_rank_inf (Y n) ((Finset.range n).sup Y)
      rw [hd, FiniteMassSubmoduleSystem.rank_bot] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact powLePowLeftSuccLeSuccLe (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem stepBoundInProof_28 {x : M.F} {R q : ℕ} (hx : IsIntegerStepWithin x R) (hq : q ≠ 0) (m a : ℤ) :
    subInProof_30 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [IsIntegerStepWithin.stepEqIcc hx (c.isIntegralIff.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [L2Filtration.stepBoundInProof hq']
  congr 1; push_cast; field_simp; ring

theorem arithmeticActionEqCastLE {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmeticActionEqSum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem AddSubmonoidFormIsHomogeneousData.ltOrGeBotLeMem {𝔟 : SaturatedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : arithmeticAction M.W (symPowMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : AddSubmonoidFormIsHomogeneousData c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.subInProof_12 g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have hInvNonnegIdentity_4 : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.supportMemIdeal g (2 * c.R + 1) ⊓ piSubspace fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (coordImpl K _ i)).1 := by
      refine ⟨arithmeticAction M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').comap (symPowMatrix g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (iffEquivIdentity _ _).2 fun i' => ?_
        rw [arithmeticActionEqCastLE]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [coordImpl, arithmeticActionEqCastLE]
        · simp [coordImpl, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.oneLeValuation g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) hInvNonnegIdentity_4
    have ihInProof_2 : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.oneLeValuation g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, ihInProof_2⟩)
  · have hm := hπ.mem (κ i)
    rw [botIdentity_32 c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem rangeIdentity_26 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem rangeEqAdd_6 (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem stepEqTop_9 (hx : IsIntegerStepWithin x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem rangeEqPow_20 (hx : IsIntegerStepWithin x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * rank (x.step (R - i)) =
      (radius x ^ 2 + (2 * (N - R) + 1) * x.firstMoment + (N - R) * (N - R + 1) * M.mass) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, rank (x.step (R - (2 * R + i : ℕ))) = M.mass := fun i => by
    rw [stepEqTop_9 hx (by push_cast; linarith), rank_top_eq_card_mul_mass]; simp
  have spanUniv_33 := hx.addEqRange
  have sqrtLog_7 := hx.powEqFinrank
  set A := ∑ i ∈ Finset.range (2 * R), rank (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * rank (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * rank (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * rank (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      rank (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.mass := by
    simp only [htop]
    rw [← Finset.sum_mul, ← rangeEqAdd_6 k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * spanUniv_33 + (-1 / 2 : ℝ) * (sqrtLog_7 + h2)

theorem rangeIdentity_28 (hx : IsIntegerStepWithin x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, rank (x.step (R - i)) = x.firstMoment + (N - R) * M.mass ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * rank (x.step (R - i)) =
      (radius x ^ 2 + (2 * (N - R) + 1) * x.firstMoment + (N - R) * (N - R + 1) * M.mass) / 2 := by
  refine ⟨?_, rangeEqPow_20 hx hN⟩
  have h1 := rangeEqPow_20 hx (N := N + 1) (by omega)
  have h0 := rangeEqPow_20 hx hN
  have hN' : rank (x.step (R - N)) = M.mass := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [stepEqTop_9 hx (by linarith), rank_top_eq_card_mul_mass]; simp
  have hs := rangeIdentity_26 (fun i => rank (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), rank (x.step (R - i))) N, rangeIdentity_26,
    Finset.sum_range_succ (fun i => rank (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem rangeLeAdd_4 (hx : IsIntegerStepWithin x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), rank (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ResidueGeometry.onePoint_11 x a + ResidueGeometry.onePoint_10 x a := by
  obtain rfl : a = R - s := by linarith
  rw [rangeIdentity_26 (fun i => rank (x.step (R - s - i))) (n + 1)]
  have hb := rangeEqPow_20 hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * rank (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * rank (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * rank (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, ResidueGeometry.onePoint_11, ResidueGeometry.onePoint_10]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.BinaryForms
